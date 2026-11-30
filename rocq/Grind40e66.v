Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 158). *)
Lemma NUM72X384 : 273761860 = 2 * 136880926 + 8.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
