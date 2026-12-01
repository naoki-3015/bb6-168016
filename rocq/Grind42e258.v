Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 88). *)
Lemma NUM74X107 : 2516681382 = 2516681384 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
