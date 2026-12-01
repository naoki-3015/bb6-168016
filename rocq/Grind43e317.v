Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 384). *)
Lemma NUM75X868 : 132643079 = 2 * 5196210 + 122250659.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
