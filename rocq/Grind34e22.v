Require Import Arith Lia.

(* NUM66X factored numeral identities (chunk 29). *)
Lemma NUM66X255 : 203670310 = 2 * 101835151 + 8.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
