Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 375). *)
Lemma NUM75X822 : 137839289 = 137839291 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
