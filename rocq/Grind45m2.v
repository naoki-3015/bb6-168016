Require Import Arith Lia.
Require Import Grind45h.
Lemma P77s24 : 1959700014302 <= 2175495958959.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
