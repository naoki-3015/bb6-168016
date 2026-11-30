Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 52). *)
Lemma NUM71X146 : 221248228 = S 221248227.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
