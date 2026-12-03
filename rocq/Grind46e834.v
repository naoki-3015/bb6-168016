Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 766). *)
Lemma NUM78X4488 : 211360290 = 2 * 20915255 + 169529780.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
