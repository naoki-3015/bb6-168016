Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 79). *)
Lemma NUM70X382 : 53167452 = 53167454 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
