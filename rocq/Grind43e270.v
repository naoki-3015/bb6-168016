Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 341). *)
Lemma NUM75X95 : 142729560 = 142729562 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
