Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 163). *)
Lemma NUM69X451 : 50931785 = 50931787 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
