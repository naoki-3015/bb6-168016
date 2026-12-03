Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 727). *)
Lemma NUM78X1160 : 244401234 = 2 * 122200615 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
