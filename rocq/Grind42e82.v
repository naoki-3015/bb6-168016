Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 172). *)
Lemma NUM74X9 : 245140837 = S 245140836.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
