(* ================================================================= *)
(* Phase 72: CASCADE72 segments CASCADE72k. *)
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
               Grind40g5.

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

Lemma CASCADE72k : forall w,
  hsteps (HB [101623; 52301; 6626; 993; 508; 5] 91985 1 3 (repeat (1, 2) 300761 ++ (1289664, 2) :: (1, 1) :: repeat (1, 2) 2721262 ++ (18994438, 2) :: (1, 1) :: repeat (1, 2) 221248228 ++ (1158754783, 2) :: (1, 1) :: repeat (1, 2) 2589186773 ++ (21744689052, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1)
         (HB [101623; 52301; 6626; 993; 508; 5] 392746 1 601525 ((1289664, 2) :: (1, 1) :: repeat (1, 2) 2721262 ++ (18994438, 2) :: (1, 1) :: repeat (1, 2) 221248228 ++ (1158754783, 2) :: (1, 1) :: repeat (1, 2) 2589186773 ++ (21744689052, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1).
Proof.
  intro w.
  replace 392746 with (91985 + 300761)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 601525 with (3 + 2 * 300761)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 370: M pop12 (300761,) *)
  apply (pop12 300761 [101623; 52301; 6626; 993; 508; 5] 91985 3 ((1289664, 2) :: (1, 1) :: repeat (1, 2) 2721262 ++ (18994438, 2) :: (1, 1) :: repeat (1, 2) 221248228 ++ (1158754783, 2) :: (1, 1) :: repeat (1, 2) 2589186773 ++ (21744689052, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1); closearith.
Qed.

(* CASCADE72l: steps 371-426 of the CASCADE72 chain. *)
