Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 701). *)
Lemma NUM78X511 : 271052974 = 2 * 135526485 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
