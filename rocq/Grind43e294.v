Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 363). *)
Lemma NUM75X771 : 141004327 = 141004329 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
