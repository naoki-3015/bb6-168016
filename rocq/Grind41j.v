(* ================================================================= *)
(* Phase 73: CASCADE73 segments CASCADE73d and the CASCADE73 assembly. *)
(* ================================================================= *)

Require Import List Bool Arith Lia ZArith.
Import ListNotations.
Require Import TM Sections Mirror TokenPass Recoord Era Esc Dev
               Grind Grind2 Grind3 Grind4 Grind5 Grind6 Grind7 Grind8
               Grind9 Grind10 Grind11 Grind12 Grind13 Grind14 Grind15
               Grind16 Grind17 Grind18 Grind19 Grind20 Grind21 Grind22
               Grind23 Grind24 Grind25 Grind26 Grind26a Grind26b
               Grind26c Grind26d Grind26e Grind26f Grind26g Grind27a
               Grind27b Grind27c Grind27d Grind27e Grind27f Grind27g
               Grind41 Grind41g1 Grind41g2 Grind41s.

(* Section equality: componentwise, arithmetic leaves by lia.      *)
Ltac sec_eq :=
  repeat (first [ solve [reflexivity] | solve [lia] | f_equal ]).

(* Closed-numeral arithmetic: literals >= 7426 are parsed as       *)
(* Nat.of_num_uint atoms, which lia cannot relate to variables;    *)
(* for purely closed <= goals the boolean check decides them.      *)
Ltac closearith :=
  first [ lia
        | cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc];
          try (rewrite !Nat.tail_mul_spec); nia ].

Lemma CASCADE73d : forall w,
  hsteps (HB [314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 366492895227 1 3 (repeat (1, 2) 904006860902 ++ w) 1)
         (HB [314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 1270499756129 1 1808013721807 (w) 1).
Proof.
  intro w.
  rewrite S73rd1.
  rewrite S73rd2.
  (* step 17: M pop12 (904006860902,) *)
  apply (pop12 904006860902 [314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 366492895227 3 (w) 1); exact S73rd3.
Qed.

Lemma CASCADE73 : forall w,
  hsteps (HC [658375001412; 145941053091; 22294047517; 11347936802; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 0 3 2 (repeat (1, 2) 904006860900 ++ w) 1)
         (HB [314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 1270499756129 1 1808013721807 (w) 1).
Proof.
  intro w.
  apply (hsteps_trans _ (HB [5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 11347936802 1 22294047519 (repeat (1, 2) 145941053091 ++ (366492895228, 2) :: (1, 1) :: repeat (1, 2) 904006860902 ++ w) 1)).
  { apply (CASCADE73a w). }
  apply (hsteps_trans _ (HB [5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 157288989893 1 314176153701 ((366492895228, 2) :: (1, 1) :: repeat (1, 2) 904006860902 ++ w) 1)).
  { apply (CASCADE73b w). }
  apply (hsteps_trans _ (HB [314176153701; 157288989893; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 366492895227 1 3 (repeat (1, 2) 904006860902 ++ w) 1)).
  { apply (CASCADE73c w). }
  apply (CASCADE73d w).
Qed.
