(* ================================================================= *)
(* Phase 72: CASCADE72 segments CASCADE72g. *)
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
               Grind40g1.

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

Lemma CASCADE72g : forall w,
  hsteps (HB [42771; 25607; 4763; 2774; 454; 83; 54; 5] 27151 1 3 (repeat (1, 2) 150379 ++ (530560, 2) :: (1, 1) :: repeat (1, 2) 1360629 ++ (24436964, 2) :: (1, 1) :: repeat (1, 2) 221248228 ++ (1158754783, 2) :: (1, 1) :: repeat (1, 2) 2589186773 ++ (21744689052, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1)
         (HB [42771; 25607; 4763; 2774; 454; 83; 54; 5] 177530 1 300761 ((530560, 2) :: (1, 1) :: repeat (1, 2) 1360629 ++ (24436964, 2) :: (1, 1) :: repeat (1, 2) 221248228 ++ (1158754783, 2) :: (1, 1) :: repeat (1, 2) 2589186773 ++ (21744689052, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1).
Proof.
  intro w.
  replace 177530 with (27151 + 150379)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 300761 with (3 + 2 * 150379)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 307: M pop12 (150379,) *)
  apply (pop12 150379 [42771; 25607; 4763; 2774; 454; 83; 54; 5] 27151 3 ((530560, 2) :: (1, 1) :: repeat (1, 2) 1360629 ++ (24436964, 2) :: (1, 1) :: repeat (1, 2) 221248228 ++ (1158754783, 2) :: (1, 1) :: repeat (1, 2) 2589186773 ++ (21744689052, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1); closearith.
Qed.

(* CASCADE72h: steps 308-314 of the CASCADE72 chain. *)
