Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 73). *)
Lemma NUM69X434 : 379530110 = 379530112 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
