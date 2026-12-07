"""Decode an explicit transport encoding and authenticate the exact Git bytes."""
import base64
import binascii
import hashlib
import re


def decode_verified_payload(row, expected_git_blob):
    """Return exact payload bytes, or fail before the caller writes any file.

    Legacy rows omit ``encoding`` and carry UTF-8 text. Binary rows explicitly
    use ``base64``. ASCII whitespace wrapping is accepted for GitHub's base64
    transport; canonical base64 after removal of that wrapping is required.
    No newline normalization or error-tolerant Unicode conversion occurs.
    """
    if not isinstance(row, dict) or not isinstance(row.get('content'), str):
        raise ValueError('Payload content must be a string')
    if not isinstance(expected_git_blob, str) or re.fullmatch('[0-9a-f]{40}', expected_git_blob) is None:
        raise ValueError('Expected Git blob must be a lowercase SHA1')
    encoding = row.get('encoding', 'utf-8')
    if encoding == 'utf-8':
        data = row['content'].encode('utf-8', errors='strict')
    elif encoding == 'base64':
        compact = re.sub(r'[ \t\r\n]', '', row['content'])
        try:
            data = base64.b64decode(compact.encode('ascii'), validate=True)
        except (UnicodeEncodeError, binascii.Error) as error:
            raise ValueError('Invalid base64 payload') from error
        if base64.b64encode(data).decode('ascii') != compact:
            raise ValueError('Noncanonical base64 payload')
    else:
        raise ValueError('Unsupported payload encoding: ' + repr(encoding))
    actual = hashlib.sha1(b'blob ' + str(len(data)).encode('ascii') + b'\0' + data).hexdigest()
    if actual != expected_git_blob:
        raise ValueError('Payload Git blob mismatch: ' + str(row.get('path', '<unnamed>')))
    return data
