Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 108). *)
Lemma NUM69X773 : 130744074 = 130744076 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
