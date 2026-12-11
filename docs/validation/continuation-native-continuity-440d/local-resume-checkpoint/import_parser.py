"""Read-only Lean import parser copied from preserved source-qualification tooling."""
import re

def imports(path):
    # Imports are in the initial header. Skip nested comments while reading only
    # that header; strings in subsequent declarations cannot create false edges.
    s = path.read_text()
    result, i = [], 0
    while i < len(s):
        while i < len(s) and s[i].isspace():
            i += 1
        if s.startswith('--', i):
            end = s.find('\n', i)
            i = len(s) if end < 0 else end+1
            continue
        if s.startswith('/-', i):
            depth = 1
            i += 2
            while depth:
                opening,closing = s.find('/-',i),s.find('-/',i)
                if closing < 0:
                    raise ValueError(f'Unterminated comment: {path}')
                if 0 <= opening < closing:
                    depth += 1
                    i = opening+2
                else:
                    depth -= 1
                    i = closing+2
            continue
        end = s.find('\n', i)
        if end < 0:
            end = len(s)
        line = s[i:end].split('--',1)[0].strip()
        i = end+1
        if not line or line in {'module', 'prelude'}:
            continue
        m = re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(.+)', line)
        if m:
            for token in m.group(1).split():
                if token == 'all':
                    continue
                if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9'.]*", token):
                    raise ValueError(f'Unrecognized import token {token!r}: {path}')
                if token not in result:
                    result.append(token)
        else:
            # Lean imports form the initial header; later strings may contain
            # text that happens to begin with the word "import".
            break
    return result
