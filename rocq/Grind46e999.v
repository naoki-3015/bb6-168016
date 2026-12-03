Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 914). *)
Lemma NUM78X3557 : 87405320 = 2 * 19229854 + 48945612.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
