Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 698). *)
Lemma NUM78X2364 : 278759603 = 2 * 139379800 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
