(* ================================================================= *)
(* Phase 75: CASCADE75 segments CASCADE75mf. *)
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
               Grind43e11 Grind43e16 Grind43g208.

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

Lemma CASCADE75mf : forall w,
  hsteps (HB [346708; 37023; 4469; 677; 111; 20; 0] 665921 1 587764 ((1, 1) :: repeat (1, 2) 3177208 ++ (27004630, 2) :: (1, 1) :: repeat (1, 2) 68924002 ++ (1641042389, 2) :: (1, 1) :: repeat (1, 2) 3645774046 ++ (4206580135, 2) :: (1, 1) :: repeat (1, 2) 24707493404 ++ (314358534628, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1)
         (HB [346708; 37023; 4469; 677; 111; 20; 0] 665922 1 587765 (repeat (1, 2) 3177208 ++ (27004630, 2) :: (1, 1) :: repeat (1, 2) 68924002 ++ (1641042389, 2) :: (1, 1) :: repeat (1, 2) 3645774046 ++ (4206580135, 2) :: (1, 1) :: repeat (1, 2) 24707493404 ++ (314358534628, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1).
Proof.
  intro w.
  (* step 9715: P POP *)
  rewrite NUM75X1246.
  rewrite NUM75X1247.
  apply (sPOP1 [346708; 37023; 4469; 677; 111; 20; 0] 665921 587764 (repeat (1, 2) 3177208 ++ (27004630, 2) :: (1, 1) :: repeat (1, 2) 68924002 ++ (1641042389, 2) :: (1, 1) :: repeat (1, 2) 3645774046 ++ (4206580135, 2) :: (1, 1) :: repeat (1, 2) 24707493404 ++ (314358534628, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1); closearith.
Qed.

(* CASCADE75mg: steps 9716-9716 of the CASCADE75 chain. *)
