"""Pipe the authenticated HHO index file into the prime-value classifier.

Usage: python3 bacher_prime_spectrum.py twobillion.tar.bz2 /tmp/bacher_prime_spectrum
Use --report output.txt to retain its finite certificates.
"""
from argparse import ArgumentParser
from pathlib import Path
from subprocess import PIPE,Popen
from tempfile import TemporaryFile

from missing_squareclasses import primary


def check(archive,program):
    with TemporaryFile() as output, Popen([str(program.resolve()),"2147483647"],
                                          stdin=PIPE,stdout=output) as proc:
        try:
            for chunk in primary(archive):
                proc.stdin.write(chunk)
        finally:
            proc.stdin.close()
        status=proc.wait()
        if status:
            raise RuntimeError(f"classifier exited with code {status}")
        output.seek(0)
        return output.read().decode()


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("archive",type=Path)
    parser.add_argument("program",type=Path)
    parser.add_argument("--report",type=Path)
    args=parser.parse_args()
    text=check(args.archive,args.program)
    print(text,end="")
    if args.report:
        args.report.write_text(text)
