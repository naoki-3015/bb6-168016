(* ================================================================= *)
(* Phase 67: CASCADE67 segments CASCADE67bw. *)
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
               Grind35e10 Grind35e16 Grind35e17 Grind35e20 Grind35g46.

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

Lemma CASCADE67bw : forall w,
  hsteps (HB [170513; 99576; 13612; 2517; 264; 35; 20; 0] 471325 1 882755 ((1393066, 2) :: (1, 1) :: repeat (1, 2) 5865860 ++ (18329192, 2) :: (1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)
         (HB [882755; 471325; 170513; 99576; 13612; 2517; 264; 35; 20; 0] 1393065 1 3 (repeat (1, 2) 5865860 ++ (18329192, 2) :: (1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
Proof.
  intro w.
  (* step 2149: sTUP *)
  apply (hsteps_trans _ (HC [170513; 99576; 13612; 2517; 264; 35; 20; 0] 471325 882754 2 ((1393064, 2) :: (1, 1) :: repeat (1, 2) 5865860 ++ (18329192, 2) :: (1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X280.
    rewrite NUM67X281.
    apply (sTUP [170513; 99576; 13612; 2517; 264; 35; 20; 0] 471325 882755 1393066 2 ((1, 1) :: repeat (1, 2) 5865860 ++ (18329192, 2) :: (1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 2150: hGRIND_even 441375 *)
  apply (hsteps_trans _ (HB [170513; 99576; 13612; 2517; 264; 35; 20; 0] 471324 1 882754 ((2, 2) :: (1393064, 2) :: (1, 1) :: repeat (1, 2) 5865860 ++ (18329192, 2) :: (1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X282.
    rewrite NUM67X283.
    apply (hGRIND_even 441375 [170513; 99576; 13612; 2517; 264; 35; 20; 0] 471324 ((1393064, 2) :: (1, 1) :: repeat (1, 2) 5865860 ++ (18329192, 2) :: (1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 2151: P TUP2_1 *)
  apply (hsteps_trans _ (HC [471325; 170513; 99576; 13612; 2517; 264; 35; 20; 0] 882754 1 2 ((1393062, 2) :: (1, 1) :: repeat (1, 2) 5865860 ++ (18329192, 2) :: (1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X284.
    rewrite NUM67X285.
    rewrite NUM67X286.
    apply (sTUP2_1 [170513; 99576; 13612; 2517; 264; 35; 20; 0] 471324 882753 1393064 ((1, 1) :: repeat (1, 2) 5865860 ++ (18329192, 2) :: (1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 2152: P TDN *)
  apply (hsteps_trans _ (HB [471325; 170513; 99576; 13612; 2517; 264; 35; 20; 0] 882754 1 4 ((1393062, 2) :: (1, 1) :: repeat (1, 2) 5865860 ++ (18329192, 2) :: (1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    apply (sTDN [471325; 170513; 99576; 13612; 2517; 264; 35; 20; 0] 882754 ((1393062, 2) :: (1, 1) :: repeat (1, 2) 5865860 ++ (18329192, 2) :: (1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
  }
  (* step 2153: sTUP *)
  apply (hsteps_trans _ (HC [471325; 170513; 99576; 13612; 2517; 264; 35; 20; 0] 882754 3 2 ((1393060, 2) :: (1, 1) :: repeat (1, 2) 5865860 ++ (18329192, 2) :: (1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X287.
    apply (sTUP [471325; 170513; 99576; 13612; 2517; 264; 35; 20; 0] 882754 4 1393062 2 ((1, 1) :: repeat (1, 2) 5865860 ++ (18329192, 2) :: (1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 2154: CLEANG_even 696529 *)
  apply (hsteps_trans _ (HB [471325; 170513; 99576; 13612; 2517; 264; 35; 20; 0] 882754 1 1393064 ((2, 2) :: (1, 1) :: repeat (1, 2) 5865860 ++ (18329192, 2) :: (1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X288.
    rewrite NUM67X289.
    apply (CLEANG_even 696529 [471325; 170513; 99576; 13612; 2517; 264; 35; 20; 0] 882754 ((1, 1) :: repeat (1, 2) 5865860 ++ (18329192, 2) :: (1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 2155: P TRANS2_1 *)
  rewrite NUM67X290.
  rewrite NUM67X291.
  rewrite NUM67X292.
  apply (sTRANS2_1 [471325; 170513; 99576; 13612; 2517; 264; 35; 20; 0] 882754 1393063 1 (repeat (1, 2) 5865860 ++ (18329192, 2) :: (1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
Qed.

(* CASCADE67bx: steps 2156-2156 of the CASCADE67 chain. *)
