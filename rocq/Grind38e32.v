Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 38). *)
Lemma NUM70X24 : 1234351398 = 1234351400 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
