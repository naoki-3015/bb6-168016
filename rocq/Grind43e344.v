Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 408). *)
Lemma NUM75X1001 : 99029563 = 2 * 23221090 + 52587383.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
