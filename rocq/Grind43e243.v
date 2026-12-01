Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 317). *)
Lemma NUM75X2084 : 194588394 = 194588396 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
