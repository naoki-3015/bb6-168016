(* ================================================================= *)
(* Phase 75: CASCADE75 segments CASCADE75li. *)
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
               Grind43g194.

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

Lemma CASCADE75li : forall w,
  hsteps (HB [377811; 200654; 27364; 8823; 5195; 579; 151; 83; 33; 19; 0] 146379 1 3 (repeat (1, 2) 1253318 ++ (1620391, 2) :: (1, 1) :: repeat (1, 2) 33651804 ++ (1778890395, 2) :: (1, 1) :: repeat (1, 2) 3645774046 ++ (4206580135, 2) :: (1, 1) :: repeat (1, 2) 24707493404 ++ (314358534628, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1)
         (HB [377811; 200654; 27364; 8823; 5195; 579; 151; 83; 33; 19; 0] 1399697 1 2506639 ((1620391, 2) :: (1, 1) :: repeat (1, 2) 33651804 ++ (1778890395, 2) :: (1, 1) :: repeat (1, 2) 3645774046 ++ (4206580135, 2) :: (1, 1) :: repeat (1, 2) 24707493404 ++ (314358534628, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1).
Proof.
  intro w.
  replace 1399697 with (146379 + 1253318)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 2506639 with (3 + 2 * 1253318)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 9062: M pop12 (1253318,) *)
  apply (pop12 1253318 [377811; 200654; 27364; 8823; 5195; 579; 151; 83; 33; 19; 0] 146379 3 ((1620391, 2) :: (1, 1) :: repeat (1, 2) 33651804 ++ (1778890395, 2) :: (1, 1) :: repeat (1, 2) 3645774046 ++ (4206580135, 2) :: (1, 1) :: repeat (1, 2) 24707493404 ++ (314358534628, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1); closearith.
Qed.

(* CASCADE75lj: steps 9063-9068 of the CASCADE75 chain. *)
