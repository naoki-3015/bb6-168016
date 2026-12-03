Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 693). *)
Lemma NUM78X2365 : 278759606 = 2 * 139379800 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
