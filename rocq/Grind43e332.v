Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 398). *)
Lemma NUM75X1761 : 104024023 = 104024025 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
