Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 164). *)
Lemma NUM74X779 : 300352429 = 300352431 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
