(* ================================================================= *)
(* Phase 67: CASCADE67 segments CASCADE67by. *)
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
               Grind35e12 Grind35e21 Grind35e22 Grind35e24 Grind35e25 Grind35e26 Grind35e27 Grind35e28 Grind35e34 Grind35m1 Grind35g48.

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

Lemma CASCADE67by : forall w,
  hsteps (HB [882755; 471325; 170513; 99576; 13612; 2517; 264; 35; 20; 0] 7258925 1 11731723 ((18329192, 2) :: (1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)
         (HB [11731723; 7258925; 882755; 471325; 170513; 99576; 13612; 2517; 264; 35; 20; 0] 18329191 1 3 (repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
Proof.
  intro w.
  (* step 2157: sTUP *)
  apply (hsteps_trans _ (HC [882755; 471325; 170513; 99576; 13612; 2517; 264; 35; 20; 0] 7258925 11731722 2 ((18329190, 2) :: (1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X293.
    rewrite NUM67X294.
    apply (sTUP [882755; 471325; 170513; 99576; 13612; 2517; 264; 35; 20; 0] 7258925 11731723 18329192 2 ((1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 2158: hGRIND_even 5865859 *)
  apply (hsteps_trans _ (HB [882755; 471325; 170513; 99576; 13612; 2517; 264; 35; 20; 0] 7258924 1 11731722 ((2, 2) :: (18329190, 2) :: (1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X295.
    rewrite NUM67X296.
    apply (hGRIND_even 5865859 [882755; 471325; 170513; 99576; 13612; 2517; 264; 35; 20; 0] 7258924 ((18329190, 2) :: (1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); [exact P67u2158 | exact P67s2158].
  }
  (* step 2159: P TUP2_1 *)
  apply (hsteps_trans _ (HC [7258925; 882755; 471325; 170513; 99576; 13612; 2517; 264; 35; 20; 0] 11731722 1 2 ((18329188, 2) :: (1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X297.
    rewrite NUM67X298.
    rewrite NUM67X299.
    apply (sTUP2_1 [882755; 471325; 170513; 99576; 13612; 2517; 264; 35; 20; 0] 7258924 11731721 18329190 ((1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 2160: P TDN *)
  apply (hsteps_trans _ (HB [7258925; 882755; 471325; 170513; 99576; 13612; 2517; 264; 35; 20; 0] 11731722 1 4 ((18329188, 2) :: (1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    apply (sTDN [7258925; 882755; 471325; 170513; 99576; 13612; 2517; 264; 35; 20; 0] 11731722 ((18329188, 2) :: (1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
  }
  (* step 2161: sTUP *)
  apply (hsteps_trans _ (HC [7258925; 882755; 471325; 170513; 99576; 13612; 2517; 264; 35; 20; 0] 11731722 3 2 ((18329186, 2) :: (1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X300.
    apply (sTUP [7258925; 882755; 471325; 170513; 99576; 13612; 2517; 264; 35; 20; 0] 11731722 4 18329188 2 ((1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 2162: CLEANG_even 9164592 *)
  apply (hsteps_trans _ (HB [7258925; 882755; 471325; 170513; 99576; 13612; 2517; 264; 35; 20; 0] 11731722 1 18329190 ((2, 2) :: (1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X301.
    rewrite NUM67X302.
    apply (CLEANG_even 9164592 [7258925; 882755; 471325; 170513; 99576; 13612; 2517; 264; 35; 20; 0] 11731722 ((1, 1) :: repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); exact P67s2162.
  }
  (* step 2163: P TRANS2_1 *)
  rewrite NUM67X303.
  rewrite NUM67X304.
  rewrite NUM67X305.
  apply (sTRANS2_1 [7258925; 882755; 471325; 170513; 99576; 13612; 2517; 264; 35; 20; 0] 11731722 18329189 1 (repeat (1, 2) 71045854 ++ (635127521, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
Qed.

(* CASCADE67bz: steps 2164-2164 of the CASCADE67 chain. *)
