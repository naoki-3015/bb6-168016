Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 80). *)
Lemma NUM70X390 : 53167452 = 2 * 26583723 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
