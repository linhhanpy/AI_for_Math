PYTHON ?= python3
XELATEX ?= xelatex
TEXFLAGS := -interaction=nonstopmode -halt-on-error -file-line-error -output-directory=build

.PHONY: all check papers formal figure
all: check papers

check:
	$(PYTHON) checks/verify.py

papers: paper/Bateman-Horn-en.pdf paper/Bateman-Horn-zh.pdf

paper/Bateman-Horn-%.pdf: paper/Bateman-Horn-%.tex paper/style.tex paper/main.tex paper/divisor.pdf
	mkdir -p build
	$(XELATEX) $(TEXFLAGS) $<
	$(XELATEX) $(TEXFLAGS) $<
	cp build/$(@F) $@

formal:
	lake build
	lake env lean formal/Audit.lean

figure:
	$(PYTHON) checks/make_figure.py
