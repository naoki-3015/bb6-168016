Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 340). *)
Lemma NUM75X90 : 142729562 = 142729564 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
