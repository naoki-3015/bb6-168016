(* ================================================================= *)
(* Phase 75: CASCADE75 segments CASCADE75jm. *)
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
               Grind43g157.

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

Lemma CASCADE75jm : forall w,
  hsteps (HB [88021; 46410; 3957; 1121; 688; 83; 33; 19; 0] 18061 1 3 (repeat (1, 2) 225304 ++ (302438, 2) :: (1, 1) :: repeat (1, 2) 2205898 ++ (371546, 2) :: (1, 1) :: repeat (1, 2) 11610544 ++ (99029569, 2) :: (1, 1) :: repeat (1, 2) 283782432 ++ (69744184, 2) :: (1, 1) :: repeat (1, 2) 1443066714 ++ (1432260215, 2) :: (1, 1) :: repeat (1, 2) 11637616593 ++ (363773521438, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1)
         (HB [88021; 46410; 3957; 1121; 688; 83; 33; 19; 0] 243365 1 450611 ((302438, 2) :: (1, 1) :: repeat (1, 2) 2205898 ++ (371546, 2) :: (1, 1) :: repeat (1, 2) 11610544 ++ (99029569, 2) :: (1, 1) :: repeat (1, 2) 283782432 ++ (69744184, 2) :: (1, 1) :: repeat (1, 2) 1443066714 ++ (1432260215, 2) :: (1, 1) :: repeat (1, 2) 11637616593 ++ (363773521438, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1).
Proof.
  intro w.
  replace 243365 with (18061 + 225304)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 450611 with (3 + 2 * 225304)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 8239: M pop12 (225304,) *)
  apply (pop12 225304 [88021; 46410; 3957; 1121; 688; 83; 33; 19; 0] 18061 3 ((302438, 2) :: (1, 1) :: repeat (1, 2) 2205898 ++ (371546, 2) :: (1, 1) :: repeat (1, 2) 11610544 ++ (99029569, 2) :: (1, 1) :: repeat (1, 2) 283782432 ++ (69744184, 2) :: (1, 1) :: repeat (1, 2) 1443066714 ++ (1432260215, 2) :: (1, 1) :: repeat (1, 2) 11637616593 ++ (363773521438, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1); closearith.
Qed.

(* CASCADE75jn: steps 8240-8246 of the CASCADE75 chain. *)
