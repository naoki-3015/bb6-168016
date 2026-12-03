Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1083). *)
Lemma NUM78X4449 : 41552366 = 2 * 20776181 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
