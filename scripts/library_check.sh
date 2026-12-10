#!/bin/sh
# Library check: the development and Solution without warnings; the Challenge (whose bodies are `sorry`) builds.
set -eu
lake build --wfail PermutationRecords Solution
lake build Challenge
