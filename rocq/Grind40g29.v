(* ================================================================= *)
(* Phase 72: CASCADE72 segments CASCADE72av. *)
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
               Grind40g28.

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

Lemma CASCADE72av : forall w,
  hsteps (HB [81889; 27037; 13886; 1374; 475; 304; 49; 5] 162888 1 45753 (repeat (1, 2) 1662473 ++ (4887120, 2) :: (1, 1) :: repeat (1, 2) 11286817 ++ (206783971, 2) :: (1, 1) :: repeat (1, 2) 442496460 ++ (273761861, 2) :: (1, 1) :: repeat (1, 2) 2589186773 ++ (21744689052, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1)
         (HB [81889; 27037; 13886; 1374; 475; 304; 49; 5] 1825361 1 3370699 ((4887120, 2) :: (1, 1) :: repeat (1, 2) 11286817 ++ (206783971, 2) :: (1, 1) :: repeat (1, 2) 442496460 ++ (273761861, 2) :: (1, 1) :: repeat (1, 2) 2589186773 ++ (21744689052, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1).
Proof.
  intro w.
  replace 1825361 with (162888 + 1662473)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 3370699 with (45753 + 2 * 1662473)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 1446: M pop12 (1662473,) *)
  apply (pop12 1662473 [81889; 27037; 13886; 1374; 475; 304; 49; 5] 162888 45753 ((4887120, 2) :: (1, 1) :: repeat (1, 2) 11286817 ++ (206783971, 2) :: (1, 1) :: repeat (1, 2) 442496460 ++ (273761861, 2) :: (1, 1) :: repeat (1, 2) 2589186773 ++ (21744689052, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1); closearith.
Qed.

(* CASCADE72aw: steps 1447-1453 of the CASCADE72 chain. *)
