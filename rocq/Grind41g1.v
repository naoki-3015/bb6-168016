(* ================================================================= *)
(* Phase 73: CASCADE73 segments CASCADE73b. *)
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
               Grind41s Grind41.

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

Lemma CASCADE73b : forall w,
  hsteps (HB [5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 11347936802 1 22294047519 (repeat (1, 2) 145941053091 ++ (366492895228, 2) :: (1, 1) :: repeat (1, 2) 904006860902 ++ w) 1)
         (HB [5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 157288989893 1 314176153701 ((366492895228, 2) :: (1, 1) :: repeat (1, 2) 904006860902 ++ w) 1).
Proof.
  intro w.
  rewrite S73rb1.
  rewrite S73rb2.
  (* step 9: M pop12 (145941053091,) *)
  apply (pop12 145941053091 [5868482479; 3006963066; 245140838; 31687688; 13880557; 8471662; 1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 11347936802 22294047519 ((366492895228, 2) :: (1, 1) :: repeat (1, 2) 904006860902 ++ w) 1); exact S73rb3.
Qed.

(* CASCADE73c: steps 10-16 of the CASCADE73 chain. *)
