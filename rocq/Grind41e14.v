Require Import Arith Lia.

(* NUM73X factored numeral identities (chunk 21). *)
Lemma NUM73X7 : 11347936802 = S 11347936801.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
