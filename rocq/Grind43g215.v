(* ================================================================= *)
(* Phase 75: CASCADE75 segments CASCADE75mu. *)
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
               Grind43g214.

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

Lemma CASCADE75mu : forall w,
  hsteps (HB [109013; 56710; 7374; 1207; 666; 40; 14; 5] 204783 1 3 (repeat (1, 2) 702712 ++ (1744286, 2) :: (1, 1) :: repeat (1, 2) 6942182 ++ (13120264, 2) :: (1, 1) :: repeat (1, 2) 68924002 ++ (1641042389, 2) :: (1, 1) :: repeat (1, 2) 3645774046 ++ (4206580135, 2) :: (1, 1) :: repeat (1, 2) 24707493404 ++ (314358534628, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1)
         (HB [109013; 56710; 7374; 1207; 666; 40; 14; 5] 907495 1 1405427 ((1744286, 2) :: (1, 1) :: repeat (1, 2) 6942182 ++ (13120264, 2) :: (1, 1) :: repeat (1, 2) 68924002 ++ (1641042389, 2) :: (1, 1) :: repeat (1, 2) 3645774046 ++ (4206580135, 2) :: (1, 1) :: repeat (1, 2) 24707493404 ++ (314358534628, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1).
Proof.
  intro w.
  replace 907495 with (204783 + 702712)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 1405427 with (3 + 2 * 702712)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 10352: M pop12 (702712,) *)
  apply (pop12 702712 [109013; 56710; 7374; 1207; 666; 40; 14; 5] 204783 3 ((1744286, 2) :: (1, 1) :: repeat (1, 2) 6942182 ++ (13120264, 2) :: (1, 1) :: repeat (1, 2) 68924002 ++ (1641042389, 2) :: (1, 1) :: repeat (1, 2) 3645774046 ++ (4206580135, 2) :: (1, 1) :: repeat (1, 2) 24707493404 ++ (314358534628, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1); closearith.
Qed.

(* CASCADE75mv: steps 10353-10359 of the CASCADE75 chain. *)
