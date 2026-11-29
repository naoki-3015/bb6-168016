Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 104). *)
Lemma NUM69X778 : 130744077 = S (S 130744075).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
