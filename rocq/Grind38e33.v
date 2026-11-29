Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 39). *)
Lemma NUM70X25 : 1234351398 = 2 * 590591972 + 53167454.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
