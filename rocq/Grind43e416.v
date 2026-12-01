Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 473). *)
Lemma NUM75X2079 : 65738718 = 2 * 32869357 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
