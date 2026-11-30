(* ================================================================= *)
(* Phase 72: CASCADE72 segments CASCADE72na. *)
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
               Grind40e227 Grind40e248 Grind40g232.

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

Lemma CASCADE72na : forall w,
  hsteps (HB [145941053091; 22294047517; 11347936802; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 209859576511 1 6976011100 ((1, 1) :: repeat (1, 2) 448515424900 ++ w) 1)
         (HB [145941053091; 22294047517; 11347936802; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 209859576512 1 6976011101 (repeat (1, 2) 448515424900 ++ w) 1).
Proof.
  intro w.
  (* step 9932: P POP *)
  rewrite NUM72X1328.
  rewrite NUM72X1329.
  apply (sPOP1 [145941053091; 22294047517; 11347936802; 5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 209859576511 6976011100 (repeat (1, 2) 448515424900 ++ w) 1); closearith.
Qed.

(* CASCADE72nb: steps 9933-9933 of the CASCADE72 chain. *)
