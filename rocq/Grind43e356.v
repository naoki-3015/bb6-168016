Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 419). *)
Lemma NUM75X382 : 89086055 = 89086054 + 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
