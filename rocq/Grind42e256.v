Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 86). *)
Lemma NUM74X101 : 2516681386 = 2516681388 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
