/*
 * Copyright (C) 2005 to 2014 by Jonathan Duddington
 * email: jonsd@users.sourceforge.net
 * Copyright (C) 2015-2017, 2020 Reece H. Dunn
 *
 * This program is free software; you can redistribute it and/or modify
 * it under the terms of the GNU General Public License as published by
 * the Free Software Foundation; either version 3 of the License, or
 * (at your option) any later version.
 *
 * This program is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU General Public License for more details.
 *
 * You should have received a copy of the GNU General Public License
 * along with this program; if not, see: <http://www.gnu.org/licenses/>.
 */

#ifndef ESPEAK_NG_TRANSLATEWORD_H
#define ESPEAK_NG_TRANSLATEWORD_H

#include <stdbool.h>

#include <espeak-ng/espeak_ng.h>
#include <espeak-ng/encoding.h>

#ifdef __cplusplus
extern "C"
{
#endif

int TranslateWord3(Translator *tr, char *word_start, WORD_TAB *wtab, int wtab_remaining, char *word_out, bool *any_stressed_words, ALPHABET *current_alphabet, char word_phonemes[], size_t size_word_phonemes);

// A pronunciation the caller supplies for one word of the text: the word
// whose original characters are exactly [start, end), counted from the start
// of the text, is pronounced as `phonemes` (mnemonics of the current voice,
// stress marks included), as if its *_list entry said so: what the entry
// says about the next word ($verbf) still applies. A dictionary phrase that
// takes in the word and already says it this way is kept, with the phrase's
// stress; one that says it differently is not used. Everything around it (the
// other words, stress across the clause, the phoneme list rules) is computed
// as usual. TranslateWord3 sets `used` when the word is pronounced this way; a
// range that is not one word stays unused.
typedef struct {
	int start;
	int end;
	const char *phonemes;
	int used;
} WORD_PRONUNCIATION;

// The pronunciations for the next synthesis, owned by the caller until it
// sets them again (count 0 to clear).
void SetWordPronunciations(WORD_PRONUNCIATION *words, int count);

// Does a dictionary phrase over the first `words` entries of wtab, encoded as
// `phonemes`, say every supplied word among them the way it was supplied?
bool PhraseSaysSuppliedWords(const WORD_TAB *wtab, int words, const char *phonemes);

// Which letters of its word each part of the last TranslateWord3 result was
// spoken from: the spelled-out letters, each prefix, each letter group the
// stem's rules matched (or the whole stem for a dictionary entry, split
// after each apostrophe where the entry marks the parts with ||+), and the
// suffixes. Part i covers the next `count` source phonemes (see
// IsSourcePhoneme) of the word's phonemes, spoken from the bytes
// [start, end) of word_sources_base. n_word_sources is 0 when the parts are
// not known; the whole word is then the source of every phoneme.
typedef struct {
	int count;
	int start;
	int end;
} WORD_SOURCE;
#define N_WORD_SOURCES 64
extern WORD_SOURCE word_sources[N_WORD_SOURCES];
extern int n_word_sources;
extern const char *word_sources_base;

// A phoneme code that becomes a phoneme of its own in the phoneme list: not a
// stress, length, pause, word-break or control code. Stress assignment adds
// and removes only those, so the count of these is stable across it.
bool IsSourcePhoneme(unsigned char code);
int CountSourcePhonemes(const char *phonemes);

// TranslateRules reports to this sink, when set, each letter group it
// translates: sink(output buffer, phonemes appended, first letter, end of
// the letters); and sink(output buffer, NULL, NULL, NULL) whenever it starts
// (or restarts) appending to that buffer.
extern void (*rule_source_sink)(const char *buffer, const char *phonemes, const char *from, const char *to);

// TranslateRules removes an accent it has no rule for by replacing the
// letter with one byte and moving the letters after it back over the
// rest: `removed` bytes, the first moved letter now at `at`. Positions in
// the current word recorded from then on are mapped back to the original
// letters, until TranslateRules restores the word from its copy
// (WordLettersRestored).
void WordLettersCompacted(const char *at, int removed);
void WordLettersRestored(void);

// Set by whatever else moves the word's letters to other bytes of its
// buffer (Dutch suffix removal doubles a vowel into the next byte): the
// positions TranslateWord3 records would name the wrong letters, so it
// leaves that word's sources unknown. TranslateWord3 clears it.
extern bool word_letters_moved;

#ifdef __cplusplus
}
#endif

#endif
