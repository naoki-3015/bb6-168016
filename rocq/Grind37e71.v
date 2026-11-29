Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 162). *)
Lemma NUM69X446 : 50931789 = S 50931788.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
