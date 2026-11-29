Require Import Arith Lia.

(* NUM66X factored numeral identities (chunk 42). *)
Lemma NUM66X131 : 51480610 = S 51480609.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
