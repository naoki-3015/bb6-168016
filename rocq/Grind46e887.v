Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 813). *)
Lemma NUM78X1187 : 162437840 = 2 * 30594382 + 101249076.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
