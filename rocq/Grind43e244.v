Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 318). *)
Lemma NUM75X2085 : 194588394 = 2 * 65738718 + 63110958.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
