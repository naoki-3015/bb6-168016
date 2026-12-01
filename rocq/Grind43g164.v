(* ================================================================= *)
(* Phase 75: CASCADE75 segments CASCADE75jv. *)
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
               Grind43g163.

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

Lemma CASCADE75jv : forall w,
  hsteps (HB [19621; 10750; 1245; 201; 102; 0] 20415 1 3 (repeat (1, 2) 88021 ++ (67321, 2) :: (1, 1) :: repeat (1, 2) 450611 ++ (1607111, 2) :: (1, 1) :: repeat (1, 2) 4411799 ++ (3158489, 2) :: (1, 1) :: repeat (1, 2) 23221092 ++ (52587383, 2) :: (1, 1) :: repeat (1, 2) 283782432 ++ (69744184, 2) :: (1, 1) :: repeat (1, 2) 1443066714 ++ (1432260215, 2) :: (1, 1) :: repeat (1, 2) 11637616593 ++ (363773521438, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1)
         (HB [19621; 10750; 1245; 201; 102; 0] 108436 1 176045 ((67321, 2) :: (1, 1) :: repeat (1, 2) 450611 ++ (1607111, 2) :: (1, 1) :: repeat (1, 2) 4411799 ++ (3158489, 2) :: (1, 1) :: repeat (1, 2) 23221092 ++ (52587383, 2) :: (1, 1) :: repeat (1, 2) 283782432 ++ (69744184, 2) :: (1, 1) :: repeat (1, 2) 1443066714 ++ (1432260215, 2) :: (1, 1) :: repeat (1, 2) 11637616593 ++ (363773521438, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1).
Proof.
  intro w.
  replace 108436 with (20415 + 88021)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 176045 with (3 + 2 * 88021)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 8437: M pop12 (88021,) *)
  apply (pop12 88021 [19621; 10750; 1245; 201; 102; 0] 20415 3 ((67321, 2) :: (1, 1) :: repeat (1, 2) 450611 ++ (1607111, 2) :: (1, 1) :: repeat (1, 2) 4411799 ++ (3158489, 2) :: (1, 1) :: repeat (1, 2) 23221092 ++ (52587383, 2) :: (1, 1) :: repeat (1, 2) 283782432 ++ (69744184, 2) :: (1, 1) :: repeat (1, 2) 1443066714 ++ (1432260215, 2) :: (1, 1) :: repeat (1, 2) 11637616593 ++ (363773521438, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1); closearith.
Qed.

(* CASCADE75jw: steps 8438-8443 of the CASCADE75 chain. *)
