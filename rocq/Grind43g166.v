(* ================================================================= *)
(* Phase 75: CASCADE75 segments CASCADE75jx. *)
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
               Grind43g165.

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

Lemma CASCADE75jx : forall w,
  hsteps (HB [108436; 19621; 10750; 1245; 201; 102; 0] 176044 1 67320 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 450611 ++ (1607111, 2) :: (1, 1) :: repeat (1, 2) 4411799 ++ (3158489, 2) :: (1, 1) :: repeat (1, 2) 23221092 ++ (52587383, 2) :: (1, 1) :: repeat (1, 2) 283782432 ++ (69744184, 2) :: (1, 1) :: repeat (1, 2) 1443066714 ++ (1432260215, 2) :: (1, 1) :: repeat (1, 2) 11637616593 ++ (363773521438, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1)
         (HB [108436; 19621; 10750; 1245; 201; 102; 0] 176045 1 67322 ((1, 1) :: repeat (1, 2) 450611 ++ (1607111, 2) :: (1, 1) :: repeat (1, 2) 4411799 ++ (3158489, 2) :: (1, 1) :: repeat (1, 2) 23221092 ++ (52587383, 2) :: (1, 1) :: repeat (1, 2) 283782432 ++ (69744184, 2) :: (1, 1) :: repeat (1, 2) 1443066714 ++ (1432260215, 2) :: (1, 1) :: repeat (1, 2) 11637616593 ++ (363773521438, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1).
Proof.
  intro w.
  replace 176045 with (176044 + 1)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 67322 with (67320 + 2 * 1)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 8444: M pop12 (1,) *)
  apply (pop12 1 [108436; 19621; 10750; 1245; 201; 102; 0] 176044 67320 ((1, 1) :: repeat (1, 2) 450611 ++ (1607111, 2) :: (1, 1) :: repeat (1, 2) 4411799 ++ (3158489, 2) :: (1, 1) :: repeat (1, 2) 23221092 ++ (52587383, 2) :: (1, 1) :: repeat (1, 2) 283782432 ++ (69744184, 2) :: (1, 1) :: repeat (1, 2) 1443066714 ++ (1432260215, 2) :: (1, 1) :: repeat (1, 2) 11637616593 ++ (363773521438, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1); closearith.
Qed.

(* CASCADE75jy: steps 8445-8445 of the CASCADE75 chain. *)
