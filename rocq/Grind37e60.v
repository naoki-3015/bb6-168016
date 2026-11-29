Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 152). *)
Lemma NUM69X134 : 63496940 = 63496942 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
