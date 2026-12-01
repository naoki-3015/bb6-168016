Require Import Arith Lia.
Require Import Grind42h.
Lemma P74s4078 : 4513245 + 1 <= 41945310.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
