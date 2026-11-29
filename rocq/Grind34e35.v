Require Import Arith Lia.

(* NUM66X factored numeral identities (chunk 40). *)
Lemma NUM66X127 : 51480610 = 51480611 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
