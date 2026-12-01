Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 186). *)
Lemma NUM74X312 : 160223668 = 160223669 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
